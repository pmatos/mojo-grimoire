def bump(mut x: Int) -> Int:
    x += 1
    return x


def show(a: Array[Int, 2], b: Int):
    print(a[0], a[1], b)


def show_list(a: List[Int], b: Int):
    print(a, b)


def main():
    var x = 1
    show([x, x], bump(x))
    x = 1
    show_list([x], bump(x))
    x = 1
    print([x], [x], bump(x))
