def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    print(len(f([1, 2, 3])))
