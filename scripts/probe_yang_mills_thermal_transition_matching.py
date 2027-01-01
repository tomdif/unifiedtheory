"""Exact small-matrix checks of the weighted Wilson transition matching bound."""

from itertools import permutations, product
from math import isqrt


def schatten_fourth_power(entries, columns):
    row_a = entries[:columns]
    row_b = entries[columns:]
    aa = sum(x*x for x in row_a)
    bb = sum(x*x for x in row_b)
    ab = sum(x*y for x, y in zip(row_a, row_b))
    return aa*aa + bb*bb + 2*ab*ab


def check_family(columns, allowed_weights, allowed_entries):
    size = 2*columns
    source_data = [
        ([b*b for b in matrix], schatten_fourth_power(matrix, columns))
        for matrix in product(allowed_entries, repeat=size)
    ]
    checks = 0
    for weights in product(allowed_weights, repeat=size):
        def sum_of_squares(edge_pair):
            j, k = edge_pair
            return weights[j]**2 + weights[columns+k]**2

        best_pair = max(permutations(range(columns), 2), key=sum_of_squares)
        optimum = sum_of_squares(best_pair)
        for squares, cost in source_data:
            signal = sum(w*q for w, q in zip(weights, squares))
            assert signal*signal <= optimum*cost
            checks += 1
        # A partial-permutation source attains the bound on every tested payoff.
        near_a, near_b = best_pair
        saturated = [0]*size
        for edge in (near_a, columns+near_b):
            saturated[edge] = isqrt(weights[edge])
            assert saturated[edge]**2 == weights[edge]
        cost = schatten_fourth_power(saturated, columns)
        signal = sum(w*b*b for w, b in zip(weights, saturated))
        assert signal*signal == optimum*cost
    return checks


if __name__ == "__main__":
    signed_checks = check_family(2, (0, 1, 4), (-2, -1, 0, 1, 2))
    graph_checks = check_family(3, (0, 1), (-1, 0, 1))
    print(f"Passed {signed_checks + graph_checks} integer source/payoff checks "
          "and exact matching saturation for 145 payoff matrices.")
