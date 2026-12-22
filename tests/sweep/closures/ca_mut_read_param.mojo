def f(a: Int):
    def h() {mut a}:
        print(a)
    h()


def main():
    f(1)
