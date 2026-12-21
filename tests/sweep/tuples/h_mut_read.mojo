def two(mut a: Int, b: Int):
    a += b


def main():
    var t = (1, 2)
    two(t[0], t[1])
    two(t[0], t[0])
    print(t)
