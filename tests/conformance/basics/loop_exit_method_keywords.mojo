struct S:
    var n: Int
    def __init__(out self):
        self.n = 1
    def break(self) -> Int:
        return self.n
    def continue(mut self):
        self.n += 1

def main():
    var s = S()
    _ = s.break()
    s.continue()
    print(s.break())
