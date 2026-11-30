"""A ruler: the unit bank's content gate at its founding, as a product and a cap. The readout's head part rho (an entry of R along a
head's drive) grows at a rate set by the head's share s at the answer; the gate's chart l (bits) grows at a rate set by s * rho; the
share is a logistic of the chart from its founded value. An entry steps by at most the rate a section, so rho moves at most the rate
and l at most 64 * 0.8 * rate (64 drive coordinates of mean size 0.8). The two constants are the first arm's (200 sections): a gain
of 0.022 bits at a share of 0.07 (rho = 0.009), and a role contrast of +0.23 bits on the slowest circle."""
def run(mult_a=1.0, signal=1.0, s0=0.052, sections=3000, rate=2.0 ** -12):
    k1 = 4.5e-5 / 0.07
    k2 = signal * (0.23 / 200) / (0.052 * 0.0045)
    rho, l, out = 0.0, 0.0, {}
    for t in range(1, sections + 1):
        s = s0 * 2 ** l / (1 + s0 * (2 ** l - 1))
        rho += min(k1 * s, rate)
        l += min(mult_a * k2 * s * rho, mult_a * 64 * 0.8 * rate)
        if t in (200, 400, 600, 800, 1000, 1400, 2000):
            out[t] = (round(l, 2), round(s, 3))
        if s > 0.5 and 'open' not in out:
            out['open'] = t
    return out
if __name__ == '__main__':
    for name, kw in (('the line\'s rate, the contrast at 200 all signal', {}), ('half signal', {'signal': .5}), ('a quarter signal', {'signal': .25}),
                     ('the gate\'s weights three octaves up, all signal', {'mult_a': 8}), ('three octaves up, a quarter signal', {'mult_a': 8, 'signal': .25})):
        print(name, '(section: chart in bits, head\'s share):', run(**kw))
