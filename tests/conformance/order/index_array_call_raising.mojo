def rz(i: Int) raises -> Int:
    return i


def two(i: Int, j: Int) -> Int:
    return i


def main():
    var a: Array[Int, 2] = [1, 2]
    print(a[two(rz(1), nope)])
