def g(mut x: Int):
    print("mut")


def g(x: Bool):
    print("bool")


def main():
    var xs: List[Int] = [1, 2]
    ref r = xs^.__getitem__(0)
    g(r)
