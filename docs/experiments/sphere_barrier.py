"""Sphere-state barrier for local Bohr-set density increments (see docs/ROUTE_TO_1_5.md).

A = {x in box : sum x_i^2 = r} is 3AP-free (strict convexity). Its relative density in a
sub-box is max_r P(Q = r), with Q = sum x_i^2 and x uniform on the sub-box. We compute this
exactly (convolution) and compare gains with the heuristics:
  shrink all sides by t    -> gain ~ t^-2        (log-gain 2 log(1/t), cost d log(1/t))
  pin M of d coordinates   -> gain ~ (1-M/d)^-1/2 (tiny when M << d)
  shift box off-centre     -> gain < 1
"""
import numpy as np

def dist_sq(lo, hi):
    v = np.arange(lo, hi + 1) ** 2
    p = np.bincount(v).astype(float)
    return p / p.sum()

def maxpdf(intervals):
    p = np.array([1.0])
    for lo, hi in intervals:
        p = np.convolve(p, dist_sq(lo, hi))
    return p.max()

def run(d, h):
    base = maxpdf([(-h, h)] * d)
    out = [f"d={d} h={h} base={base:.3e}"]
    for t in (0.9, 0.75, 0.5):
        hh = int(round(t * h))
        g = maxpdf([(-hh, hh)] * d) / base
        out.append(f"shrink t={hh/h:.2f}: gain {g:.3f} pred {(hh/h)**-2:.3f}")
    for M in (1, d // 10, d // 4):
        g = maxpdf([(0, 0)] * M + [(-h, h)] * (d - M)) / base
        out.append(f"pin M={M}: gain {g:.4f} pred {(1-M/d)**-0.5:.4f}")
    g = maxpdf([(0, 2 * h)] * d) / base
    out.append(f"shift to [0,2h]: gain {g:.3f}")
    return out

if __name__ == "__main__":
    for d, h in ((40, 10), (80, 6), (160, 4)):
        print("; ".join(run(d, h)))
