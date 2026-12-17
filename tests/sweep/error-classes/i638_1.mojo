struct Nope:
    pass


struct S(Nope):
    var x: Int


def main():
    print(1)
