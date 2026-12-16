def trim(mut n: Int):
    n = 1


def main():
    var xs: List[Array[Int, 2]] = [[1, 2], [3, 4]]
    trim(xs._len)
    print(xs, xs.capacity())
