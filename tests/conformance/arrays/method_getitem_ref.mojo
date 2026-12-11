def bump(mut x: Int):
    x += 100


def main():
    var a = [1, 2, 3]
    ref r = a.__getitem__(1)
    r = 9
    bump(a.__getitem__(0))
    print(a[0], a[1], a[2])
    ref s = a.__getitem__(2)
    a = [4, 5, 6]
    print(s)
