struct S:
    var n: Int
    def __init__(out self):
        self.n = 1
    def m(mut self):
        self.n = 2
        return [self.n, 3]

def main():
    var s = S()
    s.m()
