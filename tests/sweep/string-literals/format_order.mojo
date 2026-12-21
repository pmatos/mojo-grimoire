def a() -> Int:
    print("a")
    return 1

def b() -> Int:
    print("b")
    return 2

def main():
    print("{1}{0}".format(a(), b()))
