def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def g(var a: List[Int]) -> ref [a] List[Int]:
    return f(a^)


def main():
    print(1)
