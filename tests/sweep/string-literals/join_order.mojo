def a() -> String:
    print("a")
    return ","

def b() -> List[Int]:
    print("b")
    return [1, 2]

def main():
    print(a().join(b()))
