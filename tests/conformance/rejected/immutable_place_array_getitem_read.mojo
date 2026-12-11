def f(a: Array[Int, 3]):
    ref r = a.__getitem__(1)
    r = 9


def main():
    var a = [1, 2, 3]
    f(a)
