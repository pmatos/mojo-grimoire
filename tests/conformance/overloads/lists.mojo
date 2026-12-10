def f(k: List[Int]) -> Int:
    return 1


def f(k: List[Bool]) -> Int:
    return 2


def main():
    print(f([1, 2]), f([True]))
