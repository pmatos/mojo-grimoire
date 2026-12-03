@fieldwise_init
struct S:
    var x: Int
    def __init__(out self, x: Int):
        self.x = 7
    def __init__(out self, x: Bool):
        self.x = 8

def main():
    var s = S(4)
    print(s.x)
