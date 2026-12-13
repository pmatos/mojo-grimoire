def f(mut a: List[Int], mut b: List[Int], c: Bool) -> ref [a, b] List[Int]:
    if c:
        return a^
    return b


def main():
    var x: List[Int] = [1]
    var y: List[Int] = [1, 2]
    print(len(f(x, y, True)))
    print(len(f(x, y, False)))
    print(len(x))
