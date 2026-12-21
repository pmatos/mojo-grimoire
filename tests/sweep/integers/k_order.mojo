def v(n: Int8) -> Int8:
    print("v", n)
    return n


def main():
    print(v(100) + v(100) * v(2))
    print(v(1) << v(7), v(-128) // v(-1))
