def bad() raises -> Int:
    return 1


def f(a: Int, b: Int):
    pass


def main():
    f(b=bad(), a=True)
