struct S:
    var v: Int
    def __init__(out self):
        self.v = 0
    def m(self, x: Int) -> Int:
        return 1
    def m(self, x: Bool) -> Int:
        return 2
def main():
    var s = S()
    print(s.m(1, 2))
