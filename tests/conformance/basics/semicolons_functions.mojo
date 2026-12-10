def one() -> Int: return 1;

def twice(x: Int) -> Int: var y = x + 1; return y * 2

def early() -> Int:
    return 3; print(9)

def show(x: Int): print(x); print(x + 1)

def main(): print(one()); print(twice(3)); print(early()); show(5);
