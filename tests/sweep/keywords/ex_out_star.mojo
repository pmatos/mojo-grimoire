def mk(a: Int, *, b: Int, out r: Int):
    r = a - b


def main():
    print(mk(5, b=1))
