"""Draw the two-valley proof schematic at the manuscript's 6.5-inch text width."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq


# The coordinates separate the three radial scales for print. The grey curve is
# a drawing of the even base. No polynomial coefficients or flow solver are used.
knots = np.array([0, 0.45, 1.18, 1.86, 2.35, 3.15, 3.87, 4.50, 5.60,
                  6.15, 6.80, 7.50, 8.10, 8.75])
levels = [0, 0.14, 1.52, 0.58, 1.45, 2.74, 1.82, 2.73, 3.76,
          3.45, 2.38, 0.92, -0.56, -2.45]
profile = PchipInterpolator(knots, levels)
outer_fold = 5.60
section_radius = 4.95


def guide(turn_level, branch, launch, lower_hit, clearance):
    """Separate the two legs from their running envelopes until the turn."""
    turn = brentq(lambda r: profile(r) - turn_level, *branch)
    # Cluster points at the vertical tangent where the legs meet.
    angle = np.linspace(0, np.pi / 2, 700)
    radius = np.unique(np.r_[turn * np.sin(angle), knots[knots < turn], turn])
    values = profile(radius)
    upper = np.maximum.accumulate(values[::-1])[::-1]
    lower = np.minimum.accumulate(values[::-1])[::-1]
    taper = np.sqrt(np.maximum(0, 1 - (radius / turn) ** 4))
    upper = upper + (launch - upper[0]) * taper
    axis_gap = lower[0] - lower_hit
    if turn_level > 0:
        # Separate overlapping slow legs by a fraction of the positive
        # envelope. Confine the small axial descent to the hidden seed core.
        displacement = clearance * lower / (0.32 + lower)
        lower = lower - (displacement + axis_gap * np.exp(-(radius / 0.21)**2)) * taper
    if turn_level < 0:
        # In the negative valley range the inward graph loses little height.
        # Keep a rounded turn, monotone loss, and a small difference at the cuts.
        proximity = 0.24 + 0.76 * np.exp(-(radius / 2.3)**2)
        lower = turn_level - axis_gap * proximity * taper
    # Increasing radius traces the upper leg outward and the lower leg backward.
    if not (np.all(np.diff(upper) <= 1e-12) and np.all(np.diff(lower) >= -1e-12)
            and np.all(upper[:-1] > values[:-1]) and np.all(lower[:-1] < values[:-1])
            and np.isclose(upper[-1], lower[-1]) and np.isclose(upper[0], launch)
            and np.isclose(lower[0], lower_hit)):
        raise ValueError("A schematic leg violates its flow or turn geometry")
    return radius, upper, lower


def direction(ax, side, radius, leg, start, end):
    """An arrow along a leg in the direction used to compare the two hits."""
    ax.annotate("", xy=(side * end, np.interp(end, radius, leg)),
                xytext=(side * start, np.interp(start, radius, leg)),
                arrowprops=dict(arrowstyle="-|>", mutation_scale=12,
                                lw=1.05, color="black", shrinkA=0, shrinkB=0),
                zorder=6)


def label(ax, words, point, position, align="center"):
    ax.annotate(words, xy=point, xytext=position, ha=align, va="center",
                fontsize=8.8, zorder=9,
                bbox=dict(facecolor="white", edgecolor="none", pad=0.65),
                arrowprops=dict(arrowstyle="-", lw=0.65, color="0.23",
                                shrinkA=2, shrinkB=3))


def draw():
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9,
                         "mathtext.fontset": "stix", "pdf.fonttype": 42,
                         "lines.solid_capstyle": "round"})
    fig = plt.figure(figsize=(6.5, 3.82))
    ax = fig.add_axes((0.015, 0.17, 0.97, 0.82), xlim=(-9.05, 9.05),
                      ylim=(-3.70, 7.25))
    ax.set_axis_off()
    for start, end in [((-8.93, 0), (8.94, 0)), ((0, -2.76), (0, 7.03))]:
        ax.annotate("", xy=end, xytext=start,
                    arrowprops=dict(arrowstyle="->", color="0.56", lw=0.72,
                                    shrinkA=0, shrinkB=0), zorder=0)
    ax.text(8.90, 0.14, "$x$", fontsize=11, ha="right")
    ax.text(-0.16, 6.98, "$y$", fontsize=11, ha="right")

    radial_grid = np.unique(np.r_[np.linspace(0, knots[-1], 800), knots])
    for side in (-1, 1):
        ax.plot(side * radial_grid, profile(radial_grid), color="0.48", lw=2.0,
                zorder=1)
        for r in (1.86, 3.87, outer_fold):
            ax.plot(side * r, profile(r), "o", ms=3.8, mfc="0.48",
                    mec="white", mew=0.55, zorder=4)
    label(ax, "Inner valley", (-1.86, profile(1.86)), (-1.54, 2.38))
    label(ax, "Outer valley", (-3.87, profile(3.87)), (-3.45, 3.57))
    label(ax, "Outer fold", (-outer_fold, profile(outer_fold)), (-5.22, 4.57))

    descent = (outer_fold, knots[-1])
    # One sample per interval class, in increasing final launch order. The
    # positive incoming heights decrease from the outer valley to the inner.
    right = [
        guide(1.02, (0, 1.18), 1.48, -0.21, 0.11),
        guide(2.25, (1.86, 3.15), 2.96, -0.44, 0.17),
        guide(2.25, descent, 4.34, -0.68, 0.22),
        guide(1.02, descent, 5.04, -0.96, 0.28),
        guide(-1.36, descent, 5.75, -1.46, 0.10),
        guide(-2.00, descent, 6.50, -2.15, 0.15),
    ]
    # The highlighted pair has equal axis endpoints at the illustrated closure.
    # Its distinct negative turning levels give distinct cuts on the two sides.
    left_five = guide(-1.15, descent, 5.75, -1.46, 0.10)
    styles = ["-", "-", (0, (5, 2.1)), (0, (5, 2.1)), "-", (0, (1.1, 1.8))]
    lower_ends = (0.36, 0.70, 2.36, 1.09, 0, 3.92)
    number_radii = (0.39, 1.27, 1.08, 2.02, 3.14, 4.22)
    for number, (radius, upper, lower) in enumerate(right, start=1):
        featured = number == 5
        pen = dict(lw=1.8 if featured else 0.92,
                   color="black" if featured else "0.20",
                   ls=styles[number - 1], zorder=5 if featured else 3)
        stop = radius >= lower_ends[number - 1]
        if number <= 4 and not np.all(lower[stop] > 0):
            raise ValueError(f"Nonpositive visible inward limb on route {number}")
        ax.plot(np.r_[radius, radius[stop][-2::-1]],
                np.r_[upper, lower[stop][-2::-1]], **pen)
        r = number_radii[number - 1]
        ax.text(r, np.interp(r, radius, upper), str(number), ha="center",
                va="center", fontsize=8.8, weight="bold", zorder=8,
                color="white" if featured else "black",
                bbox=dict(boxstyle="circle,pad=.17", lw=0.75,
                          ec="black", fc="black" if featured else "white"))

    r_left, top_left, bottom_left = left_five
    r_right, top_right, bottom_right = right[4]
    if not (np.isclose(top_left[0], top_right[0]) and np.isclose(bottom_left[0], bottom_right[0])
            and np.interp(section_radius, r_left, bottom_left)
            > np.interp(section_radius, r_right, bottom_right)):
        raise ValueError("Route 5 must distinguish the cuts and share both axial hits")
    ax.plot(-np.r_[r_left, r_left[-2::-1]], np.r_[top_left, bottom_left[-2::-1]],
            color="black", lw=1.8, zorder=5)
    for side, (radius, upper, lower) in ((-1, left_five), (1, right[4])):
        cut = side * section_radius
        height = np.interp(section_radius, radius, lower)
        ax.plot([cut, cut], [-2.24, 0.54], color="0.20", lw=0.85,
                ls=(0, (4, 2)), zorder=4)
        ax.plot(cut, height, "s", ms=6.5, mfc="black", mec="white", mew=0.9,
                zorder=7)
        section = "Left section  $x=-K$\n(backward)" if side < 0 else "Right section  $x=K$\n(forward)"
        ax.text(cut, -2.46, section, ha="center", va="top", fontsize=8.6)
        direction(ax, side, radius, upper, 1.78, 2.48)
        direction(ax, side, radius, lower, 4.08, 3.35)

    ax.plot(0, top_left[0], "o", ms=6.2, mfc="black", mec="white", mew=0.75,
            zorder=7)
    ax.plot(0, bottom_left[0], "o", ms=6.0, mfc="white", mec="black", mew=1.35,
            zorder=7)
    label(ax, "Common start", (0, top_left[0]), (-2.36, 6.62))
    label(ax, "Lower hit at closure", (0, bottom_left[0]), (0, -2.83))

    groups = [(0.17, "Ordinary", "1  Inner     2  Outer"),
              (0.50, "Positive incoming", "3  Outer     4  Inner"),
              (0.83, "Negative incoming", "5  Inner     6  Outer")]
    for x, heading, classes in groups:
        fig.text(x, 0.096, heading, ha="center", weight="bold", fontsize=9.4)
        fig.text(x, 0.037, classes, ha="center", fontsize=8.8)
    fig.savefig(Path(__file__).with_suffix(".pdf"),
                metadata={"Title": "Two-valley proof roadmap",
                          "CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    draw()
