def swp(mut a: Int, mut b: Int):
    var c = a
    a = b
    b = c


def main():
    var t = (1, 2)
    swp(t[1], t[0])
    print(t)
