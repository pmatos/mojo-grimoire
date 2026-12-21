def v(x: Float64) -> Float64:
    print("v", x)
    return x


def main():
    print(v(1.5) + v(2.0) * v(0.5))
    print(v(1.0) / v(0.0), v(-1.0) ** 2)
