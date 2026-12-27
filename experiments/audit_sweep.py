"""Auditoría exacta de celdas. Ejemplo de uso: python3 audit_sweep.py 20 60

Enumera los divisores del primorial y barre todos los cambios de masa en x.
Los cálculos usan enteros en unidades de 1/(fin!). Solo se convierte en decimal
el valor aproximado que se imprime junto al mínimo exacto.
"""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from math import factorial, prod


def primes_through(limit):
    flags = [True] * (limit + 1)
    for p in range(2, limit + 1):
        if flags[p]:
            yield p
            for k in range(p * p, limit + 1, p):
                flags[k] = False


def atoms(primes, unit):
    """Para cada divisor d del primorial, devuelve unit * φ(d) / d y φ(d)."""
    for size in range(len(primes) + 1):
        for subset in combinations(primes, size):
            divisor = prod(subset)
            totient = prod(p - 1 for p in subset)
            yield (unit // divisor) * totient, totient


def make_events(start, end, unit):
    values = [0] * (2 * (end - start + 1))
    events = [(unit, 0, 0, 0)]
    for cutoff in range(start, end + 1):
        primes = list(primes_through(cutoff))
        period = prod(primes)
        totient_period = prod(p - 1 for p in primes)
        total = cutoff * (unit // period) * totient_period
        radius = unit // cutoff
        index = 2 * (cutoff - start)
        check = 0
        for point, totient in atoms(primes, unit):
            # φ(Q)/φ(d) residuos entre Q cuando d es la parte seleccionada.
            weight, remainder = divmod(total, totient)
            assert remainder == 0
            check += weight

            # Cada evento actúa estrictamente a la derecha de su posición.
            if point <= radius:
                values[index + 1] += weight
            else:
                events.append((point - radius, index, 0, weight))
            if point < unit:
                events.append((point, index, weight, -weight))
            if point + radius < unit:
                events.append((point + radius, index, -weight, 0))
        assert check == unit * cutoff
    events.sort()
    return values, events


def sweep(start, end):
    unit = factorial(end)
    values, events = make_events(start, end, unit)
    thresholds = [Fraction(3, 2), Fraction(2), Fraction(3)]
    survivors = {threshold: [0, 0] for threshold in thresholds}
    previous = 0
    pieces = 0
    best = None
    optimal_pieces = 0
    optimal_ranges = []

    for position, index, delta_left, delta_right in events:
        # En (previous, position] valen aún las masas anteriores.
        # El punto 1 del último intervalo se intersecta con el dominio (0,1).
        if position > previous:
            pieces += 1
            lower = min(values)
            if lower > 0:
                upper = max(values)
                if best is None or upper * best[1] < lower * best[0]:
                    best = upper, lower, previous, position, values.copy()
                    optimal_pieces = 0
                    optimal_ranges = []
                if upper * best[1] == lower * best[0]:
                    optimal_pieces += 1
                    if optimal_ranges and optimal_ranges[-1][1] == previous:
                        optimal_ranges[-1][1] = position
                    else:
                        optimal_ranges.append([previous, position])
                for threshold, stats in survivors.items():
                    if upper * threshold.denominator <= threshold.numerator * lower:
                        stats[0] += 1
                        stats[1] += position - previous
            previous = position
        values[index] += delta_left
        values[index + 1] += delta_right

    assert previous == unit
    print(f"Bloque {start}–{end}, {pieces} piezas en (0,1)")
    for threshold, (count, length) in survivors.items():
        print(f"Razón ≤ {threshold}, {count} piezas, longitud {Fraction(length, unit)}")
    if best is None:
        print("Todos los centros tienen alguna masa nula.")
        return
    upper, lower, left, right, winning = best
    print("Razón mínima", Fraction(upper, lower), "≈", upper / lower)
    print("Primera pieza óptima", Fraction(left, unit), Fraction(right, unit))
    print("Piezas óptimas", optimal_pieces)
    print("Intervalos maximales óptimos, abiertos a izquierda y cerrados a derecha salvo en 1")
    for a, b in optimal_ranges:
        print(Fraction(a, unit), Fraction(b, unit))
    for label, weight in [("Mínimo", lower), ("Máximo", upper)]:
        which = [
            (start + j // 2, "LR"[j % 2])
            for j, value in enumerate(winning)
            if value == weight
        ]
        print(label, "en la primera pieza", Fraction(weight, unit), which)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("end", type=int)
    args = parser.parse_args()
    if not 2 <= args.start <= args.end:
        parser.error("Se requiere 2 ≤ inicio ≤ fin.")
    sweep(args.start, args.end)
