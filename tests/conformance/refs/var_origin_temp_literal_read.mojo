def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    ref r = f([1])
    print(len(r))
