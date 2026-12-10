def g(mut x: List[Int]) -> ref[x] List[Int]:
    return x


def f(mut k: List[Int]) -> Int:
    k.append(5)
    return 1


def f(k: Bool) -> Int:
    return 2


def main():
    var a: List[Int] = [1]
    print(f(g(a)))
    print(len(a))
