def f(k: Bool) -> Int:
    return 1


def f(k: List[List[Int]]) -> Int:
    return 2


def main():
    print(f([[1], [2]]), f([[1], []]))
