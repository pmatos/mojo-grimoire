def two(mut a: Int, mut b: Int):
    a = 8
    b = 9


def main():
    var t = (1, 2)
    two(t[0], t[0])
    print(t)
