def f(mut a: List[Int], c: Bool) -> ref [a] List[Int]:
    while c:
        return a^
    return a


def main():
    var x: List[Int] = [1]
    print(len(f(x, True)))
