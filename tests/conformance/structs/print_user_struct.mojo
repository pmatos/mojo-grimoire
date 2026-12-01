@fieldwise_init
struct print(Copyable):
    var x: Int


def main():
    print(1)
    var p = print(2)
    print(p.x)
