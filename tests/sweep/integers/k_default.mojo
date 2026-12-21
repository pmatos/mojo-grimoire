def f(x: UInt8 = 255) -> UInt8:
    return x + 1


def main():
    print(f(), f(3))
