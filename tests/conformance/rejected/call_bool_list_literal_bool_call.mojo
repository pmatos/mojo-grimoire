def f(a: Bool) -> Bool:
    return a

def g() -> Bool:
    return True

def main():
    print(f([g()]))
