def f() -> Int:
    return 1

def main():
    print(f.x)
    f.x = 1
    print(f.copy())
