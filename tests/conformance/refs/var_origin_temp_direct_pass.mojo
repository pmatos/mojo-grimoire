def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def show(x: List[Int]):
    print(len(x))


def main():
    show(f([1]))
