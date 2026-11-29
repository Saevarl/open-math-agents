"""Enumerate smooth unitary perfect numbers and verify each final LRAT certificate."""
from argparse import ArgumentParser
from collections import defaultdict
from contextlib import contextmanager
from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

from smooth_support import components, primes_up_to, split, viable_rows


class Formula:
    def __init__(self):
        self.clauses = []
        self.variables = 0

    def variable(self):
        self.variables += 1
        return self.variables

    def thresholds(self, groups, cap):
        """Output j says that the integer sum is at least j, for 1 <= j <= cap."""
        if not groups:
            return []
        if len(groups) == 1:
            return groups[0][:cap]
        mid = len(groups)//2
        left = self.thresholds(groups[:mid], cap)
        right = self.thresholds(groups[mid:], cap)
        out = [self.variable() for _ in range(min(cap, len(left)+len(right)))]
        for i in range(len(left)+1):
            for j in range(min(len(right), len(out)-i)+1):
                if i+j:
                    # L >= i and R >= j imply S >= i+j.
                    self.clauses.append(([-left[i-1]] if i else []) +
                                        ([-right[j-1]] if j else []) + [out[i+j-1]])
                if i+j < len(out):
                    # S >= i+j+1 implies L >= i+1 or R >= j+1.
                    self.clauses.append(([left[i]] if i < len(left) else []) +
                                        ([right[j]] if j < len(right) else []) + [-out[i+j]])
        return out

    def write(self, path):
        with path.open('w') as stream:
            print('p cnf', self.variables, len(self.clauses), file=stream)
            for clause in self.clauses:
                print(*clause, 0, file=stream)


def balances(a, allowed):
    formula = Formula()
    selected = {}
    incoming = defaultdict(list)
    for p, rows in allowed.items():
        for e, factors in rows:
            variable = formula.variable()
            selected[p,e] = variable
            for q, valuation in factors.items():
                incoming[q].append([variable]*valuation)
    formula.clauses.append([selected[2,a]])
    for q, rows in allowed.items():
        ids = [selected[q,e] for e, _ in rows]
        formula.clauses.extend([-x, -y] for x, y in combinations(ids, 2))
        cap = max((e+(q==2) for e, _ in rows), default=0)+1
        thresholds = formula.thresholds(incoming[q], cap)
        if thresholds:
            formula.clauses.append([-thresholds[0]]+ids)
        for e, _ in rows:
            variable = selected[q,e]
            target = e+(q==2)
            lower = [thresholds[target-1]] if target <= len(thresholds) else []
            formula.clauses.append([-variable]+lower)
            if target < len(thresholds):
                formula.clauses.append([-variable, -thresholds[target]])
    return formula, selected


def verify_branch(a, seed, options, solver, checker, directory):
    allowed = viable_rows(a, seed, options)
    if not allowed[2]:
        return 0, []
    formula, selected = balances(a, allowed)
    cnf = directory/'input.cnf'
    proof = directory/'final.lrat'
    solutions = []
    while True:
        formula.write(cnf)
        proof.unlink(missing_ok=True)
        result = run([solver, '-q', '--lrat', str(cnf), str(proof)], capture_output=True, text=True)
        if result.returncode == 20 and 's UNSATISFIABLE' in result.stdout.splitlines():
            checked = run([checker, str(cnf), str(proof)], text=True, capture_output=True)
            if checked.returncode or checked.stdout.strip() != 'verified':
                raise ValueError(('LRAT verification failed', a, checked.stderr))
            return formula.variables, solutions
        if result.returncode != 10 or 's SATISFIABLE' not in result.stdout.splitlines():
            raise RuntimeError((result.returncode, result.stdout[-200:], result.stderr[-200:]))
        model = {int(v) for line in result.stdout.splitlines() if line.startswith('v ')
                 for v in line[2:].split()}
        found = [(p,e) for (p,e), var in selected.items() if var in model]
        n = prod(p**e for p,e in found)
        if not found or prod(p**e+1 for p,e in found) != 2*n:
            raise ValueError(('invalid unitary perfect number from SAT model', a, found))
        solutions.append(n)
        # Any strict extension has abundancy larger than two.
        formula.clauses.append([-selected[p,e] for p,e in found])


@contextmanager
def component_options(bound, screen):
    primes = primes_up_to(bound)
    if screen is None:
        yield components(primes)
        return
    with Popen([screen, str(bound)], text=True, stdin=PIPE, stdout=PIPE) as worker:
        @cache
        def rows(p):
            print(p, file=worker.stdin, flush=True)
            reply = list(map(int, worker.stdout.readline().split()))
            if not reply or reply[0] != p:
                raise ValueError(('invalid exponent screen response', p, reply))
            options = []
            for e in reply[1:]:
                factors, rest = split(p**e+1, primes)
                if rest == 1:
                    options.append((e, factors))
            return options

        try:
            yield rows
        finally:
            worker.stdin.close()
        if worker.wait():
            raise RuntimeError('exponent screen failed')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int)
    parser.add_argument('solver', help='path to CaDiCaL with LRAT support')
    parser.add_argument('checker', help='path to the executable built from check_smooth_lrat.lean')
    parser.add_argument('--screen', help='optional compiled smooth_exponents.c')
    args = parser.parse_args()
    if args.bound < 2:
        parser.error('bound must be at least two')
    solutions = []
    with component_options(args.bound, args.screen) as options, TemporaryDirectory() as tmp:
        for a, seed in options(2):
            count, found = verify_branch(a, seed, options, args.solver, args.checker, Path(tmp))
            print('binary exponent', a, 'variables', count, 'solutions', found, flush=True)
            solutions.extend(found)
    print('bound', args.bound, 'solutions', sorted(solutions))


if __name__ == '__main__':
    main()
