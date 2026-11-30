#!/usr/bin/env python3
"""noise_floor_sim.py: a host ruler for the record of November 29 on division (its section 5).

It runs the deposit's two moments as the engine moves them (the first by 2^-3 of its distance a section, the second by 2^-8) on
drawn covectors of unit variance, and prints: the share of the second moment the first moment's square holds under pure noise
(the law: 1/15), the share of entries above that floor (the law: 0.317), the travel the positive-part gain removes with the entry's
own moments and with a row of 64 pooled, and the mean of 15 m^2 - v beside 14 mu^2 where the covectors carry a mean. A planted law
(the mean) is recovered in the same run. Floats: a ruler, never machinery. Seeded; no input.
"""
import math
import random


def moments(entries, sections, mean, rng):
    first = [0.0] * entries
    second = [1.0] * entries
    kept = []
    for t in range(sections):
        for j in range(entries):
            g = rng.gauss(mean, 1.0)
            first[j] += (g - first[j]) / 8
            second[j] += (g * g - second[j]) / 256
        if t > sections // 2 and t % 40 == 0:
            kept.append((first[:], second[:]))
    return kept


def main():
    rng = random.Random(7)
    above = total = 0
    plain = entry = row = 0.0
    m2 = v2 = 0.0
    for first, second in moments(64, 6000, 0.0, rng):
        pooled_m = sum(m * m for m in first)
        pooled_v = sum(second)
        k_row = min(1.0, max(0.0, (15 * pooled_m - pooled_v) / (14 * pooled_m)))
        for m, v in zip(first, second):
            total += 1
            above += 15 * m * m > v
            step = m / math.sqrt(v)
            k = min(1.0, max(0.0, (15 * m * m - v) / (14 * m * m)))
            plain += step * step
            entry += (k * step) ** 2
            row += (k_row * step) ** 2
            m2 += m * m
            v2 += v
    print(f"pure noise, 64 entries: m^2 over v {m2 / v2:.4f} (law 1/15 = {1 / 15:.4f})")
    print(f"share of entries with 15 m^2 > v: {above / total:.3f} (law 0.317)")
    print(f"travel removed by the entry's own gain: {1 - entry / plain:.3f}")
    print(f"travel removed by the gain pooled over the row of 64: {1 - row / plain:.3f}")
    signed = count = 0.0
    for first, second in moments(64, 6000, 0.5, rng):
        for m, v in zip(first, second):
            signed += 15 * m * m - v
            count += 1
    print(f"planted mean 0.5: mean of 15 m^2 - v {signed / count:.3f} (law 14 mu^2 = {14 * 0.25:.3f})")


if __name__ == "__main__":
    main()
