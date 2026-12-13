def take(var x: List[Int]):
    print(len(x))


def f(mut a: List[Int]) -> ref [a] List[Int]:
    take(a^)
    a = [1, 2]
    return a^


def main():
    var x: List[Int] = [1]
    print(len(f(x)))
