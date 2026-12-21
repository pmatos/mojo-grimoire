def bump(mut x: Int8):
    x += 1


def main():
    var a = Int8(127)
    bump(a)
    print(a)
    var xs: List[Int8] = [126]
    bump(xs[0])
    bump(xs[0])
    print(xs[0])
