def f(a: Int, `if`: Int):
    print(a, `if`)


def main():
    f(`if`=1, a=2)
    f(1, 2)
    f(1, `if`=2)
