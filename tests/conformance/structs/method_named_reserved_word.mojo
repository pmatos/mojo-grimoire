struct S(Movable):
    var n: Int
    def __init__(out self):
        self.n = 1
    def class(self) -> Int:
        return self.n
    def match(self) -> Int:
        return self.class() + 1
    def in(self) -> Int:
        return self.match() + 1
    def None(self) -> Int:
        return self.in() + 1
    def __is_run_in_comptime_interpreter(self) -> Int:
        return self.None() + 1
def main():
    var s = S()
    print(s.class(), s.match(), s.in(), s.None(), s.__is_run_in_comptime_interpreter())
