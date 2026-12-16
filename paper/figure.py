"""Draw the limiting local passage and energy profile used in the proof."""

import math
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


def draw(path):
    c = Canvas(str(path), pagesize=(490, 164))
    blue = "#193750"
    green = "#056C6D"
    red = "#B04723"
    grey = "#A3B6C5"

    def label(x, y, s, size=10, color=blue, bold=False, middle=False):
        c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
        c.setFillColor(HexColor(color))
        (c.drawCentredString if middle else c.drawString)(x, y, s)

    def stroke(points, color, thick=1):
        p = c.beginPath()
        p.moveTo(*points[0])
        for point in points[1:]:
            p.lineTo(*point)
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(thick)
        c.drawPath(p)

    def dot(x, y, radius=2.0):
        c.setFillColor(HexColor(red))
        c.circle(x, y, radius, fill=1, stroke=0)

    c.setFillColor(HexColor("#F2F6F8"))
    c.roundRect(0, 0, 490, 164, 9, stroke=0, fill=1)
    stroke([(230, 17), (230, 147)], "#CFDCE3")
    label(15, 142, "The local passage", 12, green, True)
    label(246, 142, "The return displacement", 12, green, True)
    label(15, 123, "From a to its ninth power and back")
    label(246, 123, "Eight simple zeros in one energy interval")
    a, k = .8, 9
    exponent = (k - 1) / (2 * k)
    points = []
    for h in range(601):
        u = abs(h / 300 - 1)
        left, right = a**k, a
        for _ in range(65):
            t = (left + right) / 2
            if t / (u + (1 - u) * t * t)**exponent < a:
                left = t
            else:
                right = t
        points.append((36 + 164 * h / 600, 35 + 69 * t / a))
    stroke([(36, 36), (200, 36)], grey, .7)
    stroke(points, green, 1.8)
    for x, y in (points[0], points[300], points[-1]):
        dot(x, y)
    label(25, 100, "a", 10)
    label(207, 100, "a", 10)
    label(118, 21, "Small horizontal kick", 10, red, middle=True)
    stroke([(118, 33), (118, 42)], red, .8)
    stroke([(248, 71), (472, 71)], grey, .8)
    points = []
    for h in range(901):
        theta = math.pi * (h / 900)
        points.append((248 + 224 * h / 900,
                       71 + 36 * math.sin(k * theta) * math.sin(theta)))
    stroke(points, green, 1.5)
    for j in range(1, k):
        dot(248 + 224 * j / k, 71)
    label(360, 21, "Angle from 0 to a half-turn", 10, middle=True)
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw(Path(__file__).with_name("passage.pdf"))
