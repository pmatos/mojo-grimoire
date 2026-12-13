def f(mut a: List[Int]) -> ref [a] List[Int]:
    return a^


def main():
    var xs: List[Int] = [1]
    ref r = f(xs)
    r.append(2)
    print(len(xs))
