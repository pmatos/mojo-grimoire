def mk() -> List[Int]:
    return [1, 2]

def main():
    ref r = mk()
    r.append(3)
    print(r)
