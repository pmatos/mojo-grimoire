def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def use(ref a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    ref r = use(f([1]))
    print(1)
