def f(k: Array[Int, 2]) -> Int:
    return 1


def f(k: Array[Int, 3]) -> Int:
    return 2


def main():
    print(f([1, 2]), f([1, 2, 3]))
