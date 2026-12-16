def change(mut n: Int):
    n = 1


def main():
    var xs: List[Int] = [1, 2, 3]
    change(xs._len)
    print(xs, xs._len, xs.capacity())
