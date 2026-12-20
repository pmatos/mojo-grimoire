def f(y: Int, z: Int = 5) -> Int:
    return y + z


def main():
    print(f(1))
    print(f(1, 2))
