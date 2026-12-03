def f():
    var a: Int
    print(a)

@fieldwise_init
struct S:
    var x: Int
    def __init__(out self, x: Int):
        self.x = 7

def main():
    print(1)
