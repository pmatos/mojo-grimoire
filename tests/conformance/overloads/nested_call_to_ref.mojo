def h(x: Int) -> List[Int]:
    return [x, x]


def h(x: Bool) -> List[Int]:
    return [0]


def f(ref k: List[Int]) -> Int:
    return len(k)


def f(k: Bool) -> Int:
    return 9


def main():
    print(f(h(len(h(1)))))
