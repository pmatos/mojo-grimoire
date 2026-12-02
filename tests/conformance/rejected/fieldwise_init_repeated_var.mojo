@fieldwise_init
struct S:
    var x: Int
    def __init__(out self, var x: Int):
        self.x = 7

def main():
    var s = S(4)
    print(s.x)
