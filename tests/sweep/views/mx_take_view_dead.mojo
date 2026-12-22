def ml(n: Int) -> List[Int]:
    print("ml", n)
    return [n, n + 1, n + 2]


def tk(var l: List[Int]):
    print("tk", l)

def main():
    var xs = ml(1)
    var a = xs[1:]
    print(a)
    tk(xs^)
