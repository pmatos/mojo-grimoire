def f(a: Int, /):
    print("po")


def f(a: Int):
    print("pk")


def main():
    f(1)
