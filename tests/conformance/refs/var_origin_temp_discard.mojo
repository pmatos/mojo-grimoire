def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    _ = f([1])
    print(2)
