def divide(units: Int, batch: Int) raises -> Int:
    if batch == 0:
        raise Error("empty batch")
    return units // batch


def plan(batch: Int) raises -> Int:
    return divide(120, batch) + 1


def main():
    try:
        print(plan(20))
        print(plan(0))
        print("ready")
    except:
        print("invalid plan")
