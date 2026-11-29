"""Check two forced successor paths at each excluded binary valuation of e_r."""
from mersenne_one_exception import certify_prime


# Each key is t = v_2(e_r). Paths start at the component r**e_r.
WITNESSES = {
    17: {
        0: ((3,), (3,)),
        1: ((5, 3), (29, 3)),
        2: ((41761, 19, 5), (41761, 157, 79, 5)),
        3: ((18913, 7), (18913, 7)),
        4: ((257, 3), (257, 43, 11, 3)),
        5: ((1409, 3), (1409, 5, 3)),
        6: ((769, 5, 3), (769, 11, 3)),
        7: ((3329, 3), (3329, 3)),
        12: ((4169729, 3), (4169729, 5, 3)),
        13: ((65537, 3), (65537, 3)),
    },
    257: {
        0: ((3,), (43, 11, 3)),
        1: ((5,), (5,)),
        2: ((17, 3), (17, 3)),
        3: ((193, 97, 7), (193, 97, 7)),
        4: ((97, 7), (97, 7)),
        5: ((65537, 3), (65537, 3)),
        6: ((769, 5, 3), (769, 11, 3)),
        7: ((7681, 23, 3), (7681, 167, 3)),
        8: ((25601, 3), (25601, 17, 3)),
        9: ((40961, 3), (40961, 6827, 3)),
        11: ((114689, 3), (114689, 5, 3)),
        12: ((319489, 5, 3), (319489, 743, 3)),
        14: ((163841, 3), (163841, 47, 3)),
        15: ((11272193, 3), (11272193, 3)),
        16: ((786433, 11, 3), (786433, 35747, 3)),
        18: ((26214401, 3), (26214401, 137, 3)),
    },
}


def check(r, t, paths):
    first, second = paths
    assert first and second and first[-1] == second[-1]
    for path in paths:
        assert all(q != r and q % 2 and certify_prime(q) for q in path)
        assert pow(r, 1 << t, path[0]) == path[0]-1
        assert all((x+1) % q == 0 and q < x for x, q in zip(path, path[1:]))
    q = first[-1]
    if first == second:
        if len(first) == 1:
            assert pow(r, 1 << t, q*q) == q*q-1
        else:
            assert (first[-2]+1) % (q*q) == 0
    else:
        # The repeated target has two different source components.
        assert (first[-2] if len(first)>1 else r) != (second[-2] if len(second)>1 else r)


if __name__ == '__main__':
    for r, table in WITNESSES.items():
        for t, paths in table.items():
            check(r, t, paths)
        forced = 0
        while forced in table:
            forced += 1
        upper = max(max(path) for t in range(forced) for path in table[t])
        print(r, 'divisor of exponent', 1 << forced, 'or another raised prime at most', upper)
