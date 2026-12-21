def f(mut xs: List[String]) -> String:
    xs.append("z")
    return "-"

def main():
    var xs: List[String] = ["a"]
    print(String(",").join(xs), f(xs), String(",").join(xs))
